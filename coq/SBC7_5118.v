(* SBC7_5118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_5118_00 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0RG_1LE0RA_0LF0LE_1LB0LE_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0LG_1RE0LA_0RF0RE_1RB0RE_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_5118_01 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD0RG_1LE0RA_0LF0LE_1LB0LE_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RD_1LD0LG_1RE0LA_0RF0RE_1RB0RE_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5118_02 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD1RE_1LA1RG_1LF1LA_1LB0LE_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5118_03 : ~halts (TM_from_str "1RB0RC_0LA1LD_1RD1RF_1LB1RE_---1RA_1LG1LA_1LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_04 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LE_0RF0RG_1LC1RA_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_05 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LG_0RF0RE_1LC1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_06 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LG_0RF0RE_1LC1RA_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_07 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LG_0RF0RE_1LC1RA_0RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_08 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LG_0RF0RE_1LC1RA_0RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_09 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE0LG_0RF0RE_1LC1RA_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_10 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_11 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5118_12 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0LG_1RE1LF_0RF0LD_1LA0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RE_0RD0RG_1LE1RF_0LF0RD_1RA0LB_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5118_13 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RG_1RE1LC_0RF0RE_1LC1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5118_14 : ~halts (TM_from_str "1RB0RC_0LA1LE_0LD0RG_1RE1RF_0RF0RE_1LC1RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.
