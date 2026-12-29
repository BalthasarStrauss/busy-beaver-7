(* SBC7_5128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_00 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_01 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD---_1RE1LG_0RF0LC_1LC0RB_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD---_1LE1RG_0LF0RC_1RC0LB_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_5128_02 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD1LF_1LA0RB_0RB1RG_1LB---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_5128_03 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD1RG_1RE0LE_0RF1LC_1LC1RA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_04 : ~halts (TM_from_str "1RB0RC_0LA1RE_0LD1RG_1RE1LF_0RF0LC_1LC0RB_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_0RD1LG_1LE1RF_0LF0RC_1RC0LB_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_05 : ~halts (TM_from_str "1RB0RC_0LA1RE_0RD1LG_1LE1RF_0LF---_1RC0LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5128_06 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD---_0LE0RA_1RD1LF_0LG0RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5128_07 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD---_0LE0RG_1RF1RC_0RB0LD_0RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_08 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RF_0LE---_1RF0LG_0RB1LA_0RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_09 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RF_0LE---_1RF0LG_0RB1LA_0RC1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5128_10 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RF_0LE---_1RF0LG_0RB1LA_1RB1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5128_11 : ~halts (TM_from_str "1RB0RC_0LA1RE_1LD0RG_0LE0RF_1RF1RC_0RB0LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5128_12 : ~halts (TM_from_str "1RB0RC_0LA1RE_1RD0LF_0RE0RF_0LF---_1LG1RB_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LE_1LD0RF_0LE0LF_0RF---_1RG1LB_1RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_5128_13 : ~halts (TM_from_str "1RB0RC_0LA1RF_0LD---_1LE0LE_0RB1LF_0RG0LG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1LF_0RD---_1RE0RE_0LB1RF_0LG0RG_1LE1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5128_14 : ~halts (TM_from_str "1RB0RC_0LA1RF_1LD---_0LE1LD_1RA1LD_0RB0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
