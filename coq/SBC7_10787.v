(* SBC7_10787.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10787) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_00 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD1RF_1LE0RA_0RD1RF_---1LG_1LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_01 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD1RG_1LE0RA_0RD0LF_1LC0LF_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_02 : ~halts (TM_from_str "1RB1RC_0LA0RE_1RD1RG_1LE0RA_0RD0LF_1LC0LF_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10787_03 : ~halts (TM_from_str "1RB1RC_0LA0RF_0LD0LC_1LF1LE_1LA0RG_1LB0RE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_0RD0RC_1RF1RE_1RA0LG_1RB0LE_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_04 : ~halts (TM_from_str "1RB1RC_0LA0RF_0LD0RA_1LE1RD_1RC0LD_0RC0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10787_05 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LE_1LE1RC_0LF0RA_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LF_0LD0RE_1RE1LC_0RF0LA_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_06 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG0LB_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_07 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG0LD_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_08 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG1RA_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_10787_09 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG1RA_0RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10787_10 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LA0LD_1LE0RD_0LC---_1RG1RE_0RB0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10787_11 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LA0LE_1LF1LD_1RG1RF_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10787_12 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LA0LE_1RF1LD_1RG1RA_0LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10787_13 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LA0LE_1RF1LD_1RG1RA_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_10787_14 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD---_0LA0LE_1RF1LD_1RG1RA_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
