(* SBC7_17465.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17465) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17465_00 : ~halts (TM_from_str "1RB0LC_0LC0LD_1LA0RD_0RE1LF_1RC---_0LG0LF_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0RD_1RA0LD_0LE1RF_1LC---_0RG0RF_0RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C C F [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17465_01 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF0RD_1RE---_1LA1RB_1LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF0LD_1LE---_1RA1LB_1RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17465_02 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_0RE0LG_1LA0LF_1RA---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_0LE0RG_1RA0RF_1LA---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17465_03 : ~halts (TM_from_str "1RB0LC_0LC1LA_1LD0RD_0RE0LG_1LB0LF_1RA---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RA_1RD0LD_0LE0RG_1RB0RF_1LA---_0RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17465_04 : ~halts (TM_from_str "1RB0LC_0LC1LF_0RD1LB_1RE1RE_1LC1RC_0LA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0LD1RB_1LE1LE_1RC1LC_0RA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D C A [0] [0] [1;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17465_05 : ~halts (TM_from_str "1RB0LC_0LC1LF_0RD1LB_1RE1RE_1LC1RC_0LA0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RC1RF_0LD1RB_1LE1LE_1RC1LC_0RA0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17465_06 : ~halts (TM_from_str "1RB0LC_0RC0RC_0LD1RF_1RE0LG_1LB1LE_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LC_0RD1LF_1LE0RG_1RB1RE_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17465_07 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD0LF_0RE1LA_1LE1LA_0LG1LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD0RF_0LE1RA_1RE1RA_0RG1RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C D [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17465_08 : ~halts (TM_from_str "1RB0LC_0RC1LC_1LD1RE_0RC0RE_1LF0RB_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RC_1RD1LE_0LC0LE_1RF0LB_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17465_09 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0RF_0LA1RE_0RF0RA_1RB0RG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0LF_0RA1LE_0LF0LA_1LB0LG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B C D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_17465_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RD1RB_1LE0RC_1LF---_0LG0LD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_0LD1LB_1RE0LC_1RF---_0RG0RD_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D G F [0] [0] [0] [0] [1;1;0] [1;1;1] [1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17465_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RA_1LE1RF_1LA0LG_0LC1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD0LA_1RE1LF_1RA0RG_0RC1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17465_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LD_1LE1RF_0RF0LG_1RB1LB_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA1RD_1RE1LF_0LF0RG_1LB1RB_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_17465_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LG_0LE0RF_1LC0LE_0RA---_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0RG_0RE0LF_1RC0RE_0LA---_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17465_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LF_1RB0RA_1RC---_0RG0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0RG_1RA1RF_1LB0LA_1LC---_0LG0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
