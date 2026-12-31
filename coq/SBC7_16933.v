(* SBC7_16933.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16933) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_16933_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA0LE_0RG0LF_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA0RE_0LG0RF_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16933_01 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RC0LF_1LG0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LC0RF_1RG0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16933_02 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RC0LF_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LC0RF_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16933_03 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RE0LF_1LG0RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LE0RF_1RG0LC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16933_04 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LA_0RA1LE_1RE0LF_1LG0RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LD1RA_0LA1RE_1LE0RF_1RG0LC_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16933_05 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_0LB0RG_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16933_06 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_1RA---_0RA0RF_0LB0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_16933_07 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RD1LB_1RA0RG_0RA1RF_0LG1RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E D [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16933_08 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF1RD_0LE---_1LB0LF_0RG0RC_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF1LD_0RE---_1RB0RF_0LG0LC_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16933_09 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF1RD_0LE1RA_1LB0LF_0RD0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF1LD_0RE1LA_1RB0RF_0LD0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_16933_10 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RF1RD_0LE1RA_1RG0LF_0RD0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LF1LD_0RE1LA_1LG0RF_0LD0LC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16933_11 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RG1RD_0LE1RA_1LB0LF_0RD0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LG1LD_0RE1LA_1RB0RF_0LD0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16933_12 : ~halts (TM_from_str "1RB1RE_0LC1LB_1RG1RD_0LE1RA_1LB0LF_1LB0RC_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RB_1LG1LD_0RE1LA_1RB0RF_1RB0LC_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F B [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_16933_13 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LD1LB_1RE1LA_0RF1LG_0RA0LB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RC_0RD1RB_1LE1RA_0LF1RG_0LA0RB_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16933_14 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE---_0RF1RF_0LG0RC_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
