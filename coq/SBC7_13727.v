(* SBC7_13727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13727_00 : ~halts (TM_from_str "1RB0LD_1LC1LA_0LF1RD_0RG0LE_0LB0RC_1RG---_1LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0RF1LD_0LG0RE_0RB0LC_1LG---_1RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D A E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_01 : ~halts (TM_from_str "1RB0LD_1LC1LA_0RF0RD_1LF0LE_0LB0RG_1LE1RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RA_0LF0LD_1RF0RE_0RB0LG_1RE1LC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_02 : ~halts (TM_from_str "1RB0LD_1LC1LA_1LA1RD_1RE0LE_0RC0LF_0RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13727_03 : ~halts (TM_from_str "1RB0LD_1LC1LA_1RE0RB_1RC1LD_---1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_04 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_05 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_06 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_07 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0LG_1RG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0RG_1LG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_08 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0RG_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0LG_0LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_09 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_10 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13727_11 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_12 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_13 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13727_14 : ~halts (TM_from_str "1RB0LD_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
