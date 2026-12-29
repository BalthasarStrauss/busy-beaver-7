(* SBC7_4125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_4125_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LG_1LD1RE_0RB0RF_1LG1RF_0LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4125_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LG_1LE0RB_0LA0LG_1LG0RA_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RG_1RE0LB_0RA0RG_1RG0LA_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4125_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0LG_1LE0RB_0LA0LG_1LG1RF_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_0LD0RG_1RE0LB_0RA0RG_1RG1LF_0RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_4125_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1RE0RG_1RF0LG_1LG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_4125_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1RE0RG_1RF1RF_1LG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_4125_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1RE1RB_1RF0LG_1LG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_4125_06 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RA_1RE1RB_1RF1RF_1LG0RB_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4125_07 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0LE0RA_1RD1RF_1LG0LD_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4125_08 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0LE0RA_1RF0RD_1LG0LD_1RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_09 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LD_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_10 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LD_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_11 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LD_1LG1LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_12 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LD_1LG1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_13 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LF_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4125_14 : ~halts (TM_from_str "1RB0LF_1RC---_0RD0RB_0RE0RA_0LF0LF_1LG0LF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
