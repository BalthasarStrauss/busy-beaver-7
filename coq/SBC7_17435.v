(* SBC7_17435.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17435) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17435_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB1LD_0RE0LE_1RC1LF_0LG---_0RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA1LD_0LB1RD_0LE0RE_1LC1RF_0RG---_0LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17435_01 : ~halts (TM_from_str "1RB1LC_0LC0RF_0LE0LD_0RE---_1LA0LE_0RG1LB_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC0LF_0RE0RD_0LE---_1RA0RE_0LG1RB_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17435_02 : ~halts (TM_from_str "1RB1LC_0LC1LE_0RG0LD_1LA---_0LF1RE_1LC0RB_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_0LG0RD_1RA---_0RF1LE_1RC0LB_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17435_03 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LD0LD_1LE1LC_1LF0RG_1LA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RC1RE_1RD0RD_1RE1RC_1RF0LG_1RA1LF_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17435_04 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RF_0LE1RF_1LB1LF_0LA0RG_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LF_0RE1LF_1RB1RF_0RA0LG_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17435_05 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0RF_0LE1RD_1LG1LF_0LA1RB_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RD_1RD0LF_0RE1LD_1RG1RF_0RA1LB_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17435_06 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RF_0LE1RD_1LG1LF_0LA1RB_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD0LF_0RE1LD_1RG1RF_0RA1LB_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17435_07 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD0RD_0LA0RE_0LF1LE_0LB0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD0LD_0RA0LE_0RF1RE_0RB0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_17435_08 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1LE_0LA0RF_0RB---_0LG1LF_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1RE_0RA0LF_0LB---_0RG1RF_0RB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17435_09 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LF_1LA0LB_1RB1LA_1LG---_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RF_1RA0RB_1LB1RA_1RG---_1RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17435_10 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LD_1RB1LF_0LB---_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RD_1LB1RF_0RB---_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17435_11 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD0LG_1LA0LD_1RB1LF_0LF0RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD0RG_1RA0RD_1LB1RF_0RF0LE_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=111110 d1a=- *)
Lemma sbc7_17435_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD0LB_1RE0LC_---0RF_0LG1RA_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD0RB_1LE0RC_---0LF_0RG1LA_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [1;0;1] [0] [1;0;1;1;1;0] [1;1;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17435_13 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD1RE_0LA0LE_0LA0RF_0LG1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RE_1RD1LE_0RA0RE_0RA0LF_0RG1LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17435_14 : ~halts (TM_from_str "1RB1LC_0RC1LF_1LD1RD_0LA0RE_0LC0LF_0RA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC1RF_1RD1LD_0RA0LE_0RC0RF_0LA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
