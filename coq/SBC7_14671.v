(* SBC7_14671.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14671) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14671_00 : ~halts (TM_from_str "1RB0RC_1LC1LC_0LF0LD_1RE0LA_0RF0RG_1LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14671_01 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE0LD_1LC1RF_0RA0RG_0RB1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_02 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_03 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_04 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_05 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_06 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LE1LD_1RE---_1RG1LF_0LG0RA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RE1RD_1LE---_1LG1RF_0RG0LA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_07 : ~halts (TM_from_str "1RB0RC_1LC1LD_0LG0RB_0LE0RD_1LF---_1RA0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0RG0LB_0RE0LD_1RF---_1LA0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_14671_08 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0RB_0RE1RA_1LD0LF_1LG---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14671_09 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LD0LB_0RA0RG_0RE1RF_1LC1RD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14671_10 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LE1LD_0LB0LG_0LF0RE_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RE1RD_0RB0RG_0RF0LE_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E D E [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_11 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LF0LD_0RE---_0RC0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RF0RD_0LE---_0LC0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_12 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LF1LD_0RB---_0RA0LG_1RD1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RF1RD_0LB---_0LA0RG_1LD1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14671_13 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LF1LD_0RB---_0RA0LG_1RG1LA_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RF1RD_0LB---_0LA0RG_1LG1RA_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14671_14 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LF1LD_0RB0LG_0RA0LD_1RD1LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RF1RD_0LB0RG_0LA0RD_1LD1RA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
