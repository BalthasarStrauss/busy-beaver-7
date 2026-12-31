(* SBC7_14906.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14906) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14906_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14906_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC1LC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC1RC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0LD_0RE---_0LF1LA_1LG0LD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0RD_0LE---_0RF1RA_1RG0RD_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14906_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0LD_0RE---_0LF1LA_1LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0RD_0LE---_0RF1RA_1RG0RF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14906_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0LD_0RE0LF_0LF1LA_1LG---_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0RD_0LE0RF_0RF1RA_1RG---_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14906_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0RD_1LB1LE_0LF1LA_1LD0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0LD_1RB1RE_0RF1RA_1RD0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14906_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0RD_1LB1LE_0LF1LA_1LD0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0LD_1RB1RE_0RF1RA_1RD0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA0RD_1LB1LE_0LF1LG_1LD0LF_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA0LD_1RB1RE_0RF1RG_1RD0RF_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14906_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_0RE0LA_1RF1LA_1RG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_0LE0RA_1LF1RA_1LG0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LA_0RG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RA_0LG0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14906_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LA_1RG0RD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RA_1LG0LD_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14906_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LD_1RG0RD_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RD_1LG0LD_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LE_1RG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RE_1LG0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_1RF1LF_1RG0RD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_1LF1RF_1LG0LD_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14906_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RE0LA_1RF1LA_0RG0RD_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LE0RA_1LF1RA_0LG0LD_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
