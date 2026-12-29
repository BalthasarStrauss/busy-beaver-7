(* SBC7_1112.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1112) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1112_00 : ~halts (TM_from_str "1RB0LA_0LC1RB_1RF1LD_1LE1LG_1LC---_1RA1RG_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LB_1LF1RD_1RE1RG_1RC---_1LA1LG_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1112_01 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RE0LD_1LA1RD_1RF---_1RG0LG_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1112_02 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RE0LD_1LA1RD_1RF---_1RG0LG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1112_03 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RE0LD_1LA1RD_1RF---_1RG0LG_1LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1112_04 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RE0LD_1LA1RG_1RF---_1RG0LG_1LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=101101 d1a=1011 *)
Lemma sbc7_1112_05 : ~halts (TM_from_str "1RB0LA_0LC1RC_0RG1LD_0RE0LA_1RF0LF_1LA0RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1112_06 : ~halts (TM_from_str "1RB0LA_0LC1RD_0LD1LC_0RE1RF_1LA---_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1112_07 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RF1LD_1RE0LA_1LA0RB_1RG---_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_1112_08 : ~halts (TM_from_str "1RB0LA_0LC1RD_0RF1LD_1RE0LA_1LA0RF_1RG---_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_1112_09 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LB0LD_1RE1LG_0RF0RC_0RB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_1112_10 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LF1LD_0RE0LG_1LB1LE_1LA---_1RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1LD_1RF1RD_0LE0RG_1RB1RE_1RA---_1LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1112_11 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LG1LA_1LE---_1LA0RF_1RG1RE_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1112_12 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0LD0RE_1RF---_1LA0RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1112_13 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0LD0RE_1RF---_1LA0RG_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1112_14 : ~halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0LD0RE_1RF---_1LA0RG_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
