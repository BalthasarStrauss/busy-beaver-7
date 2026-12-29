(* SBC7_2702.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2702) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2702_00 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RF1LD_0LE0RG_1RC1LF_0LA1RC_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_0LF1RD_0RE0LG_1LC1RF_0RA1LC_---1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2702_01 : ~halts (TM_from_str "1RB0LD_1LB0RC_1LF1LD_0LE---_1RF1LG_0RG0LB_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RB0LC_1RF1RD_0RE---_1LF1RG_0LG0RB_0RA1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2702_02 : ~halts (TM_from_str "1RB0LD_1LB0RC_1LF1RD_0RE1LF_1LA0RG_0LD1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2702_03 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE0LD_1LA0LA_1RF0RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2702_04 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE0LD_1LA0LD_1RF0RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2702_05 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE0LD_1LA0LF_1RF0RG_1LA0RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2702_06 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE0LD_1LA1RD_1RA0RF_0RG1LA_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_07 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0LE1RF_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_08 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0LE1RF_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_09 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RB1RF_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_10 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_11 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_12 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB0RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_13 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2702_14 : ~halts (TM_from_str "1RB0LD_1LB0RC_1RE1RD_1LA0LC_0RG1RF_0RB1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
