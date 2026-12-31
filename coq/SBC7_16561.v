(* SBC7_16561.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16561) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_16561_00 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RD1LB_---0RE_1RA1RF_1RC0LD_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_0LD1RB_---0LE_1LA1LF_1LC0RD_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [0;1;0] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16561_01 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RE0RD_0RC1RC_0RF0LF_1LB---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16561_02 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RE0RD_0RC1RC_0RF0LF_1LB---_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16561_03 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RD0LB_0LA0RE_1RF0LD_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16561_04 : ~halts (TM_from_str "1RB1LG_1LC1LC_1LF1RD_0LA0RE_1LB1RE_1LD0LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RC_1RF1LD_0RA0LE_1RB1LE_1RD0RC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16561_05 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA0RD_1RF0LE_1RF---_0RB0LC_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA0LD_1LF0RE_1LF---_0LB0RC_0RF1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_06 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA1RD_---0RE_0LF1RB_0RB0LC_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA1LD_---0LE_0RF1LB_0LB0RC_0RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_07 : ~halts (TM_from_str "1RB1LG_1LC1LD_0LA1RD_0RE0LC_0LF0RC_0RB---_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0RA1LD_0LE0RC_0RF0LC_0LB---_0RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16561_08 : ~halts (TM_from_str "1RB1LG_1LC1LD_0RF0RB_1LE0RA_1RC1LF_1LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_0LF0LB_1RE0LA_1LC1RF_1RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16561_09 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_1RB1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_1LB1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16561_10 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LC_---1RE_1RF1RF_1LE0RA_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RC_---1LE_1LF1LF_1RE0LA_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_11 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LE1RD_0LG0RE_1LF1RB_0LA---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RE1LD_0RG0LE_1RF1LB_0RA---_0LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_12 : ~halts (TM_from_str "1RB1LG_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA1LE_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA1RE_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_13 : ~halts (TM_from_str "1RB1LG_1LC1LE_0LD0RD_1RF1LA_0RA0LF_0RB0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0RD0LD_1LF1RA_0LA0RF_0LB0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16561_14 : ~halts (TM_from_str "1RB1LG_1LC1LE_0RB0LD_1RA1LF_0LD0RE_0LA0LC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RE_0LB0RD_1LA1RF_0RD0LE_0RA0RC_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
