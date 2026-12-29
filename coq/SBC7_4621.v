(* SBC7_4621.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4621) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_4621_00 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0LE_1RE1RG_1LF1LB_1RA0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A B (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_4621_01 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD0RE_1LC0LB_1LG0LF_1LE---_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_02 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_0LE---_1RA1LF_1LG1RG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4621_03 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_0LE---_1RA1LF_1LG1RG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_04 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_0LE0LE_1RA1LF_1LD0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_05 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_1LC---_1RA1LF_1LG1RG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4621_06 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_1LC---_1RA1LF_1LG1RG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_4621_07 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_1LE---_1RA1LF_1LG1RG_0LE0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4621_08 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RE_1LE---_1RA1LF_1LG1RG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_4621_09 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RF_0LE1LB_0LA1LD_1RB0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_10 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RF_1RE---_0LF0LF_1RA1LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_11 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RG_0LE---_1LF1RF_0LG0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_4621_12 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RG_1LE---_1LF1RF_0LG0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_4621_13 : ~halts (TM_from_str "1RB0RA_0RC0RC_1RD1RG_1LE---_1LF1RF_1RB0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4621_14 : ~halts (TM_from_str "1RB0RA_0RC0RD_0LD---_1LE1RG_1LF0LE_1RB0LD_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC0LD_0RD---_1RE1LG_1RF0RE_1LB0RD_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
