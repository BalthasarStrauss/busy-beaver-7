(* SBC7_4478.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4478) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0LD_0RA0RA_1RA0LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0LD_0RA0RA_1RA0LD_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4478_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0LD_1LB0RA_0RE1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4478_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0LD_1LD0RA_0RE1RA_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0RE_0RA0RA_1RC---_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_05 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0RE_0RA0RA_1RC---_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC0RE_0RA0RA_1RC---_0LG1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4478_07 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC1LG_0LB0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4478_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE0LD_1LC1LG_0LD0RA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4478_09 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RE1LD_0LB1LG_---0RA_1RG0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LE1RD_0RB1RG_---0LA_1LG0RD_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4478_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF0LD_0LE0RC_0RC0LA_1LA0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF0RD_0RE0LC_0LC0RA_1RA0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4478_11 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF0LD_0LE0RD_0RC0LA_1LA0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF0RD_0RE0LD_0LC0RA_1RA0LE_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110011 d1=010011 d1a=01 *)
Lemma sbc7_4478_12 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF0LD_1LE---_1LA1LD_0LG0RC_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF0RD_1RE---_1RA1RD_0RG0LC_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4478_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF0LD_1LE1LF_0RF1LB_0LA1RE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF0RD_1RE1RF_0LF1RB_0RA1LE_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4478_14 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF1LD_0LE---_1LC0RB_0RB0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;0;0] 15000%N. Qed.
