(* SBC7_16662.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16662) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_00 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RG_1LA0RC_---1RB_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_01 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RG_1LA0RC_---1RC_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_16662_02 : ~halts (TM_from_str "1RB1RC_0LA0LF_1LD1LG_0RE1LC_0RB0LF_1RD0LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1RD1RG_0LE1RC_0LB0RF_1LD0RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16662_03 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD---_0RE0LC_0RF0RD_1LF1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD---_0LE0RC_0LF0LD_1RF1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16662_04 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LB_1LE0RF_1LG0LF_0RD1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0RB_1RE0LF_1RG0RF_0LD1RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_05 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0LE_1LC0RA_1LC0LE_0RD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_06 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD0RF_1LE0RC_1LB0LE_0LE1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD0LF_1RE0LC_1RB0RE_0RE1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16662_07 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD1RF_1LE0LE_0RC1LB_0RG0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD1LF_1RE0RE_0LC1RB_0LG0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16662_08 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD1RF_1LE0LE_0RC1LB_0RG1RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD1LF_1RE0RE_0LC1RB_0LG1LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16662_09 : ~halts (TM_from_str "1RB1RC_0LA0LG_0LD1RF_1LE0LE_0RC1LB_0RG1RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0RD1LF_1RE0RE_0LC1RB_0LG1LC_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_10 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE0RE_0LF0RB_0RB1LD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE0LE_0RF0LB_0LB1RD_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_11 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE0RE_0LF0RB_1RB1LD_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE0LE_0RF0LB_1LB1RD_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_12 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE0RE_0LF1LA_0RB1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE0LE_0RF1RA_0LB1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_13 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE1LA_0LF0RB_0RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE1RA_0RF0LB_0LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16662_14 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE1LA_0LF0RB_1RB1LD_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE1RA_0RF0LB_1LB1RD_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
