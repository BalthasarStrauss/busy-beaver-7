(* SBC7_14082.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14082) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14082_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD0LD_1LF0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14082_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF0LE_1LD0LE_0RE0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=001000 d1a=- *)
Lemma sbc7_14082_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RB_1RA0LC_0LB1LF_0LA0RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [1] [0;1;0] [1] [0;0;1;0;1;0] [0;0;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14082_03 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RE_0LF0LE_1RB0LF_1LA0RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_14082_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RE_1LE0LE_1RB0LF_1LA1RD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14082_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_---0LE_0LF0RF_1LA1RB_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14082_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LA1LE_1LC0RA_0LE1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0RA1RE_1RC0LA_0RE1LB_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_14082_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LF0LA_1LD1RD_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_14082_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RG_1LF1LA_1LC---_1RB0LC_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LG_1RF1RA_1RC---_1LB0RC_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14082_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1LC_1RE0LA_1LD0RF_1RD1RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14082_10 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RD_1RF0LE_1LD0LC_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14082_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RE_1RF0LC_1LD0LD_---0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14082_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0LA1LE_1LC0RA_0LA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0RA1RE_1RC0LA_0RA0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14082_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0LA1LE_1LC0RA_0LF0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0RA1RE_1RC0LA_0RF0RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14082_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0LA1LE_1LC0RA_1LE0LE_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0RA1RE_1RC0LA_1RE0RE_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D C [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.
