(* SBC7_2062.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2062) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_2062_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LG_1RE1RD_0RF---_0LA1RA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RG_1LE1LD_0LF---_0RA1LA_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2062_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LA_0LE---_1LF1RG_1RE1LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2062_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1LG_0LE0RB_0LF1LG_0RC0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_2062_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA1RD_0LE0RB_0LF1LG_0RC0RF_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2062_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2062_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD---_1LE1RB_1RG1LF_1LB0LE_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD---_1RE1LB_1LG1RF_1RB0RE_1RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2062_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LE_0RE1RF_1RB1LF_0RG1RC_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_0RE0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_0RE0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_1RB0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LF1RC_1RB0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2062_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LG_1RE1RB_0RF1LE_1LC0LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2062_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LG_1RE1RB_1RA1LF_1RD1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RA_0LE0RA_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LA_0RE0LA_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2062_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0RA_0LE0RD_0RA1LF_1LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LD_1LD0LA_0RE0LD_0LA1RF_1RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
