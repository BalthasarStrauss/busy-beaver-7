(* SBC7_15126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15126_00 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LA_0RD1RE_1LF0RB_0LD0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_15126_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0LA_0RD1RE_1LF0RB_1LF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=010111 d1=001011 d1a=- *)
Lemma sbc7_15126_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD0RE_1LE1RE_1RA1LF_0LC1LB_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD0LE_1RE1LE_1LA1RF_0RC1RB_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [1] [0;1;0] [1] [0;1;0;1;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15126_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1LE_0LE---_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD1RE_0RE---_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_0LE1RA_1LC1RE_0RA1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1LC1RA_1LC1RD_0RA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_06 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1LC1RA_1LC1RD_0RA1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1LC1RA_1LC1RE_0RA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1LC1RA_1LC1RE_0RA1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15126_09 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LE_0RE1LA_1LF0LB_0LC1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RE_0LE1RA_1RF0RB_0RC1LG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15126_10 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RE_1LC1RE_1RA1LB_0LE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15126_11 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RE_1LD1RE_1RA1LB_0LE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15126_12 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RE_1LE1RE_1RA1LB_0LE1LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15126_13 : ~halts (TM_from_str "1RB0RG_0RC0LG_0LD---_0LE0LA_0LF1LE_1RF1RA_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15126_14 : ~halts (TM_from_str "1RB0RG_0RC0LG_0RD---_1LE0RE_0LF1LC_0LA0RA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RG_0LD---_1RE0LE_0RF1RC_0RA0LA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
