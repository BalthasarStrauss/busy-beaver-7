(* SBC7_17921.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17921) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17921_00 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RB_0LA1LE_0LG1LF_0RB---_0LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LB_0RA1RE_0RG1RF_0LB---_0RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17921_01 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0LF_1LF1RE_0RF0RA_1LC1LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0RF_1RF1LE_0LF0LA_1RC1RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17921_02 : ~halts (TM_from_str "1RB0RD_1RC1LF_0RD0RF_1LE1RB_1LC1LA_---0LG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_0LD0LF_1RE1LB_1RC1RA_---0RG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E C [1] [0] [1;0;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17921_03 : ~halts (TM_from_str "1RB0RD_1RC1LF_1RD---_1LA1LE_0LB0RE_0LG0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1RF_1LD---_1RA1RE_0RB0LE_0RG0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17921_04 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RC_1LF1LE_0LC0LE_0LG1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD0LC_1RF1RE_0RC0RE_0RG1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_17921_05 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RC_1LF1LE_0LC0LE_1RB1LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD0LC_1RF1RE_0RC0RE_1LB1RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [1;1;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17921_06 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1LE0LA_1RF0LG_1LC0RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1RE0RA_1LF0RG_1RC0LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17921_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1LE0LA_1RF0RG_1LC0RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1RE0RA_1LF0LG_1RC0LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17921_08 : ~halts (TM_from_str "1RB0RE_0LC---_1LD0LB_1LE0LA_1RF1RF_1LC0RG_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD0RB_1RE0RA_1LF1LF_1RC0LG_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17921_09 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE0LD_0RB0RC_1RF---_1LG1RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RC_1LE0RD_0LB0LC_1LF---_1RG1LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17921_10 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE0LD_1RE0RC_1RF---_1LG1RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RC_1LE0RD_1LE0LC_1LF---_1RG1LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17921_11 : ~halts (TM_from_str "1RB0RE_0LC0LC_1RE0LD_1RE0RD_1RF---_1LG1RA_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RC_1LE0RD_1LE0LD_1LF---_1RG1LA_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17921_12 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LE1LD_1LB1LG_0LF0RB_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RE1RD_1RB1RG_0RF0LB_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17921_13 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LE1LD_1LB1LG_0LF0RB_1RG1RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RE1RD_1RB1RG_0RF0LB_1LG1LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17921_14 : ~halts (TM_from_str "1RB0RE_0LC0LE_1LE1LD_1LB1LG_0LF1LE_1RG1LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0RE_1RE1RD_1RB1RG_0RF1RE_1LG1RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
