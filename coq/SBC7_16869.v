(* SBC7_16869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16869_00 : ~halts (TM_from_str "1RB1RD_1LC1LA_0LG0RD_0RB0LE_0LF0RG_0LG---_1RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_0RG0LD_0LB0RE_0RF0LG_0RG---_1LD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16869_01 : ~halts (TM_from_str "1RB1RD_1LC1LA_0RF0RA_1LD0RE_1RB1LB_1LE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_0LF0LA_1RD0LE_1LB1RB_1RE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16869_02 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RD0LC_0LE0RA_0LG1LF_1LD0LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_1LD0RC_0RE0LA_0RG1RF_1RD0RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16869_03 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RD0LC_0LE0RA_1LC1LF_1LD0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_1LD0RC_0RE0LA_1RC1RF_1RD0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16869_04 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RD0LC_0LE0RA_1LC1LF_1LD0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RA_1LD0RC_0RE0LA_1RC1RF_1RD0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16869_05 : ~halts (TM_from_str "1RB1RD_1LC1LC_1RE0RA_1RC0LG_1LF1RD_1LB0LD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_16869_06 : ~halts (TM_from_str "1RB1RD_1LC1LD_---1LD_1RC0LE_1LF0RF_1RA0LG_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_---1RD_1LC0RE_1RF0LF_1LA0RG_1RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1;0] [1] [1;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16869_07 : ~halts (TM_from_str "1RB1RD_1LC1LD_0RE1LA_1RF0LC_0LD0RF_0RG---_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16869_08 : ~halts (TM_from_str "1RB1RD_1LC1LD_0RF0LD_1LE0RC_1RF1LA_0LD0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16869_09 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LA1RD_0RG0LE_1RF1LA_0RC---_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16869_10 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LD1LC_1RA0LE_0LF0RD_0RB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1RD1RC_1LA0RE_0RF0LD_0LB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16869_11 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LD1LC_1RA0LE_0LF0RD_0RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1RD1RC_1LA0RE_0RF0LD_0LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16869_12 : ~halts (TM_from_str "1RB1RD_1LC1LD_1LD1LC_1RA0LE_0LF0RD_0RB1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1RD1RC_1LA0RE_0RF0LD_0LB1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16869_13 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RA0LD_1RE0LB_1RF1RG_1LC0RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16869_14 : ~halts (TM_from_str "1RB1RD_1LC1LD_1RD0LC_0LE1RG_---1LF_1LG0LA_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC1RD_1LD0RC_0RE1LG_---1RF_1RG0RA_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
