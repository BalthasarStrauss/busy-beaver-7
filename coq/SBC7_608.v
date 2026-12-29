(* SBC7_608.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 608) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_608_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0LA0RE_1RF1RA_0LG0RG_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_608_01 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RD_1RG1RA_0LG0RD_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_608_02 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RF1LE_1RF0RD_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_608_03 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_0RF0RE_0LA0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_608_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD1RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_608_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE0RD_1RG1RF_0RD1RB_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_608_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE1RC_1LC0RG_1LA1LC_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_608_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RE1RC_1LC0RG_1LG0RF_0RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_608_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_1RG1RE_1RB0RA_0LE0RD_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_608_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0LE0RA_1LF1LC_0RG1RF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_608_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0LE0RA_1RA1LC_0RG1RF_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_608_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0LE0RA_1RA1LC_0RG1RF_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_608_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0LE0RA_1RA1LC_0RG1RF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_608_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB0LG_1RA0LF_0LD0RC_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB0RG_1LA0RF_0RD0LC_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_608_14 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0LB0LG_1RA1RD_0LD0RC_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_0RB0RG_1LA1LD_0RD0LC_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.
