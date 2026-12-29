(* SBC7_4656.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4656) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4656_00 : ~halts (TM_from_str "1RB0RA_0RC1LD_1RD0LE_0LC0RF_1LC1LG_1RA0RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4656_01 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD0RF_1LE---_1LA0LF_1RG0LE_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_02 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RF_1RB0LE_1LA0LD_1RG---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_03 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RF_1RB0LE_1LA0LD_1RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_04 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RF_1RB0LE_1LA0LD_1RG---_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_05 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RG_1RB0LF_1RA0LD_1LA0LD_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_06 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RG_1RB0LF_1RA0LD_1LA0LF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_07 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RG_1RB0LF_1RA0LD_1LA0RC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_4656_08 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RG_1RB0LF_1RA0LD_1LA0RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_4656_09 : ~halts (TM_from_str "1RB0RA_0RC1LF_0LD1RC_1LE0LG_1RA1LC_0RA1RF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E A F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4656_10 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0LE_0LE1LE_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0RE_0RE1RE_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4656_11 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0LE_0LE1RF_1RF1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD0RE_0RE1LF_1LF1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_4656_12 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0RE_0LE0LB_1RA0LF_0RG0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [0;1;0;0;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4656_13 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD0RG_0LE---_1RA0RD_1LA0LG_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4656_14 : ~halts (TM_from_str "1RB0RA_0RC1LF_1LD1RB_0LE1LE_0RA1LF_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RF_1RD1LB_0RE1RE_0LA1RF_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
