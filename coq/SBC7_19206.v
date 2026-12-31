(* SBC7_19206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19206_00 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD0RF_0LE0LD_1LB1LC_0LA1RB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD0LF_0RE0RD_1RB1RC_0RA1LB_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19206_01 : ~halts (TM_from_str "1RB0RG_0RC1LA_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RA_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19206_02 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD0RA_1RE0LE_0LF0LC_0LA1LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E E B [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19206_03 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1LF_0LE0LD_1RF1LC_0RA---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD1RF_0RE0RD_1LF1RC_0LA---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19206_04 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_05 : ~halts (TM_from_str "1RB0RG_0RC1LB_1RD0LE_1LB0RF_1LC1RB_1RA---_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19206_06 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD1LF_0LE0LD_1RF1LC_0RA---_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD1RF_0RE0RD_1LF1RC_0LA---_0RG0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_07 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD0LF_1LB0RE_1RA0LC_1LC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_08 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD0LF_1LB0RE_1RA1LF_1LC1RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_09 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD1RA_0RE1LF_1LF---_0LA1LB_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_10 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD1RA_0RE1LF_1LF---_0LA1RA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19206_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_0LD1RA_0RE1LF_1LF0RB_0LA1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19206_12 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD---_0LE1RA_1RD0LF_1LE1RF_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19206_13 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD---_0LE1RA_1RD0LF_1LE1RF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19206_14 : ~halts (TM_from_str "1RB0RG_0RC1LD_0RD1RA_0LE0LG_1LF0LB_1LB---_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC1RD_0LD1LA_0RE0RG_1RF0RB_1RB---_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
