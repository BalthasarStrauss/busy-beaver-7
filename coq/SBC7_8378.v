(* SBC7_8378.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8378) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8378_00 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RE_0LF0RC_0RD1RG_1LC1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8378_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RE_0LF0RC_0RD1RG_1RD1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_8378_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RE_0LF0RC_0RD1RG_1RG1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001010 d1=010010 d1a=- *)
Lemma sbc7_8378_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1RF_0LF0LE_1LF---_0RA0LG_0LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1LF_0RF0RE_1RF---_0LA0RG_0RB1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A G E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010 d1=110 d1a=1 *)
Lemma sbc7_8378_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD---_0RE1LE_1LA0LC_1RG1RG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [1;1;0] [1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8378_05 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_0LE1LD_1RE1RB_1RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8378_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RA1RE_1LA0LE_0RB---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8378_07 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RA1RE_1LA0LE_0RB---_1RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8378_08 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RA1RE_1LA0LE_0RB---_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8378_09 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RA1RE_1LA0LE_0RB---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8378_10 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RE1RE_1LA0LE_0RB---_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8378_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RE1RE_1LA0LE_0RB---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8378_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RE1RE_1LA0LE_0RB---_1RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8378_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RE1RE_1LA0LE_0RB---_1RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_8378_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RG1RE_1LA0LE_0RB---_1RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.
