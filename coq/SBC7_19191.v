(* SBC7_19191.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19191) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19191_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RA_1LB0RD_1LF1LB_1RD0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19191_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_0LD0RB_1RE0LA_0RF---_1LC1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19191_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LA_1RD1RE_0RF0RB_0RG1LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19191_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LA_1RD1RE_0RF0RB_1RG1LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19191_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LE_1RC1RA_0LD1LB_0LE1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19191_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LE_1RC1RA_0LD1LB_1LB1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19191_06 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RD_1RE0LC_0RA0LB_1RA1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D C A [1] [0] [1;0;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19191_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RE_0LE0RA_1RB0LB_0RC1RC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19191_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RE_0LE0RA_1RF0LB_0RC1LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19191_09 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_0LC1RA_1LC1RE_0RA1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19191_10 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_0LE1RC_0LF1LE_1RC0LC_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19191_11 : ~halts (TM_from_str "1RB0RG_0RC0LG_0RD1RA_0LE---_1RF0LG_1LB0RF_1LE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19191_12 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD0RA_1LE---_1LF0LD_1LA0LG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD0LA_1RE---_1RF0RD_1RA0RG_0RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=101 d1=111 d1a=1 *)
Lemma sbc7_19191_13 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1LE_1RC0LA_1LC1LF_1RA0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD1RE_1LC0RA_1RC1RF_1LA0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=- *)
Lemma sbc7_19191_14 : ~halts (TM_from_str "1RB0RG_0RC0LG_1LD1LE_1RC0RG_1LC1LF_0LD0LC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_1RD1RE_1LC0LG_1RC1RF_0RD0RC_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E C [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.
