(* SBC7_11185.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11185) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11185_00 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD---_1LE1RD_1RF0LD_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11185_01 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD---_1LE1RD_1RF0LD_1RB0RA_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11185_02 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD0LD_1LE1RD_1RF0LD_---0RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11185_03 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD0RE_1LG1LA_1LF---_0LC0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0RD0LE_1RG1RA_1RF---_0RC0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11185_04 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_0LA1LD_0RA0RF_0LC0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11185_05 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_0LA1LD_0RA0RF_0LD0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11185_06 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_0LA1LD_0RA0RF_0LD0RC_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11185_07 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_0LA1LD_0RA0RF_0LE0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11185_08 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_0LA1LD_0RA0RF_1RB0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11185_09 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_1LG1LA_1LF---_0LC0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0RD1LE_1RG1RA_1RF---_0RC0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11185_10 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_1LG1LA_1LF---_1RF0LC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0RD1LE_1RG1RA_1RF---_1LF0RC_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11185_11 : ~halts (TM_from_str "1RB1RC_1RC0RG_0RD0RA_1RE0LD_0LF---_1RA1LG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_11185_12 : ~halts (TM_from_str "1RB1RC_1RC0RG_0RD1LE_1LE0RA_1LF0LD_1LA1LE_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_0LD1RE_1RE0LA_1RF0RD_1RA1RE_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_11185_13 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LA0LD_1LC0LE_1LF0RF_0RC---_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_1RA0RD_1RC0RE_1RF0LF_0LC---_1LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11185_14 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LA1RD_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
