(* SBC7_15505.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15505) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15505_00 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RE_0RD1LE_0LA1RF_0RF1LB_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LE_0LD1RE_0RA1LF_0LF1RB_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E C [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_15505_01 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE0LB_1LF1RF_0LA0RD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE0RB_1RF1LF_0RA0LD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15505_02 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE0RB_0RF1LC_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE0LB_0LF1RC_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15505_03 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE0RB_1RB1LC_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE0LB_1LB1RC_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15505_04 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE0RE_0RF1RF_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE0LE_0LF1LF_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F F C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15505_05 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1LB_1LF0RD_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1RB_1RF0LD_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15505_06 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1LB_1RD1LF_0LA1RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1RB_1LD1RF_0RA1LB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15505_07 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RB_1RB1LC_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LB_1LB1RC_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15505_08 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RB_1RB1RF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LB_1LB1LF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15505_09 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RB_1RE1LC_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LB_1LE1RC_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_15505_10 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0LE1RE_0RF1RF_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0RE1LE_0LF1LF_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F F C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15505_11 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0RE0RB_1LF0LD_0LA1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0LE0LB_1RF0RD_0RA1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15505_12 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0RE1LB_0LA1LE_0LD1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0LE1RB_0RA1RE_0RD1LF_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15505_13 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RF_0RE1RB_1LF0LD_0LA1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LF_0LE1LB_1RF0RD_0RA1RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15505_14 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RG_0LE---_1RB1LF_0LB0RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LG_0RE---_1LB1RF_0RB0LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
