(* SBC7_5679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5679_00 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0LF_0RE1RD_1LE1LC_1LC0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0RF_0LE1LD_1RE1RC_1RC0RE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5679_01 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0LG_0LB1LE_0LF---_1RB1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0RG_0RB1RE_0RF---_1LB1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5679_02 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0LG_0LB1LE_0LF---_1RB1LD_0LF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0RG_0RB1RE_0RF---_1LB1RD_0RF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5679_03 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LC0LD_1RF1LE_0LB1RF_0RE0LA_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RG_1RC0RD_1LF1RE_0RB1LF_0LE0RA_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=1011 *)
Lemma sbc7_5679_04 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0RF_0LA0LE_0RG1LC_---1RA_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_5679_05 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RE_0LG0LE_0RF1LF_0LA0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC1RB_0LG1LF_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC1RB_0LG1LF_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_0RE---_1LC1RB_0LG1LF_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100010 d1=110110 d1a=1101 *)
Lemma sbc7_5679_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LF_1RE1RA_1LF0LB_1LG0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LG_0RE---_1LF1RB_0LA0RC_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LG_0RE---_1LF1RB_0LA0RF_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_5679_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LG_0RE---_1LF1RB_0LA1RB_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_5679_13 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0RF_1LE---_0LE0LF_1RA0LG_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_5679_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0RG_0LE---_0RF0LG_1LD0LC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.
