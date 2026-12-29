(* SBC7_024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 24) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_00 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE0RG_1LA0RF_1LF1RD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_01 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RC_1LD0RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RF_1LA1LD_---0RG_0RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_03 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LA_1RE1RG_1LF1LD_0RB0LA_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_04 : ~halts (TM_from_str "1RB0LA_0LC0RD_1RD1LB_0RE1RG_1LB1RF_0RB1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_024_05 : ~halts (TM_from_str "1RB0LA_0LC0RE_0LD0RC_1LA0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_06 : ~halts (TM_from_str "1RB0LA_0LC0RE_1RE1RD_0LD1LA_1RF---_1LC0RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0101 d1a=- *)
Lemma sbc7_024_07 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LB_1RE0RG_1LA1RC_1RC0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_024_08 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_024_09 : ~halts (TM_from_str "1RB0LA_0LC0RG_1LE1LD_1LB0LG_0RF---_1LA1LG_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LG_1RE1RD_1RB0RG_0LF---_1RA1RG_1LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_024_10 : ~halts (TM_from_str "1RB0LA_0LC1RB_0RA1LD_0LE1LF_1RC---_1LA0RG_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_0LA1RD_0RE1RF_1LC---_1RA0LG_1LA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_024_11 : ~halts (TM_from_str "1RB0LA_0LC1RC_1RF1LD_1RE1LA_1RF0RE_1RA1RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_12 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0LE---_1RF0RE_1LA0RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_024_13 : ~halts (TM_from_str "1RB0LA_0RC---_1LD1RG_1LE0RF_0RA0RF_0RC0LC_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_024_14 : ~halts (TM_from_str "1RB0LA_0RC0LA_0LD0RF_1LE0RA_1RC0LD_1RG---_1LE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
