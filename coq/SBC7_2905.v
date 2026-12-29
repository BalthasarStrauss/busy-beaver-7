(* SBC7_2905.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2905) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_2905_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LG0RC_0RB0RF_0LD---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2905_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_0LG0RC_0RB0RF_0LD---_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_2905_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LC0LD_---1LF_1RG0RA_1LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat D A F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_0RG1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_0RG1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RD1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2905_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RD1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RG1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RG1RA_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2905_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RG1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2905_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LD0LC_1RF---_1RG1RG_1RB1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2905_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LF0RA_0RB1RF_1LC0LD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LG_1RF0LA_0LB1LF_1RC0RD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_2905_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_0RG1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2905_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_0RG1RG_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_2905_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RG_1LG0LC_1RF---_1RD1RA_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.
