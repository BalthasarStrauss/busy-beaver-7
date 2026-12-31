(* SBC7_15154.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15154) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15154_00 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RA0LF_1RC1LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15154_01 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RF0LF_0LB1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_15154_02 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RE_0LE1LB_1RF0LF_0LB1LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=010011 d1a=- *)
Lemma sbc7_15154_03 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0RF_1LE1LE_0LF1LB_1LA0LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_15154_04 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0RF_1LE1LE_0LF1LB_1LA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15154_05 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1LD_1LA0LE_1LD1LF_0LA0RD_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1RD_1RA0RE_1RD1RF_0RA0LD_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15154_06 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD1LA_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD1RA_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15154_07 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD---_1LE0RG_1LG1LF_0RD0LG_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1LB_1RD---_1RE0LG_1RG1RF_0LD0RG_1LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15154_08 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE---_1LB1LF_0RG1LA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15154_09 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE---_1LB1LF_0RG1LA_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_15154_10 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15154_11 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE0RC_0LF0LD_1RF1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15154_12 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE1RA_1RG0LF_0LE0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15154_13 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_15154_14 : ~halts (TM_from_str "1RB0RG_0RC1RB_1LD0RA_0LE1RE_1RF0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
