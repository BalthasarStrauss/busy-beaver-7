(* SBC7_2243.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2243) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2243_00 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1LD_0LC1RA_0RF1LG_1RD1RC_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2243_01 : ~halts (TM_from_str "1RB0LC_1LC---_1RE1RD_0LD1LA_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_2243_02 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1LD_0LE0LG_0RF0RB_1RG0RD_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2243_03 : ~halts (TM_from_str "1RB0LC_1LC---_1RF1LD_0LE1LG_1LC1RG_1RE0RF_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_04 : ~halts (TM_from_str "1RB0LC_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2243_05 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LE0LD_1LE1LB_1RF1LG_1LC1RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RE0RD_1RE1RB_1LF1RG_1RC1LE_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_2243_06 : ~halts (TM_from_str "1RB0LC_1LC0LA_0LG0RD_1RF1LE_1RC0LA_0RB---_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RA_0RG0LD_1LF1RE_1LC0RA_0LB---_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;1;1;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_07 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_0RF1LG_0LD---_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_0LF1RG_0RD---_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_08 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_09 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA0LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA0RG_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_10 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_11 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_12 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_13 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2243_14 : ~halts (TM_from_str "1RB0LC_1LC0LC_0LE0RD_1RA1LC_1RA1LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0RC_0RE0LD_1LA1RC_1LA1RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
