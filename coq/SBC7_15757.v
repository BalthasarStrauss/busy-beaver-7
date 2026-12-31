(* SBC7_15757.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15757) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_15757_00 : ~halts (TM_from_str "1RB1LD_0RC1RC_0RD---_1LE0RF_0LF1RG_1LA0RE_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_0LD---_1RE0LF_0RF1LG_1RA0LE_0RF0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15757_01 : ~halts (TM_from_str "1RB1LD_0RC1RC_0RD0LB_1LE1LG_0LF0RA_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_0LD0RB_1RE1RG_0RF0LA_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=011001 d1a=011 *)
Lemma sbc7_15757_02 : ~halts (TM_from_str "1RB1LD_0RC1RC_0RD0LG_1LE0RF_1LF---_0LA1RB_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_0LD0RG_1RE0LF_1RF---_0RA1LB_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D G [0] [1] [0;0;1] [1] [0;0;0;0;0;1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15757_03 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LB0RD_1LE0LG_0LF0RA_0LA0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_1RB0LD_1RE0RG_0RF0LA_0RA0RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15757_04 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LC0LA_1LE0LA_1LF0RG_0RE---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LC_1RC0RA_1RE0RA_1RF0LG_0LE---_0LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_05 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0LF_0RB0LE_0LA1RD_0LG1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15757_06 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0LF_0RB0LE_0LA1RD_0LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15757_07 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0LF_0RB0LE_0LA1RD_1LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15757_08 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0LF_0RB0LE_0LA1RF_0LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_09 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RF_0RB0LE_0LA---_0RG0LA_0LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_10 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RF_0RB0LE_0LA---_0RG0LA_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_11 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RE_0LA0RF_0RD0RG_0RC0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_12 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RE_0LA0RF_0RD1RG_0RC0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15757_13 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD1RF_0RB0LE_0RF---_0LG0RC_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15757_14 : ~halts (TM_from_str "1RB1LD_0RC1RD_0LD0RG_1RE0RF_0LA0RA_1LC0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC1LD_0RD0LG_1LE0LF_0RA0LA_1RC0RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.
