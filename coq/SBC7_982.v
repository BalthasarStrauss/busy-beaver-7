(* SBC7_982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_982_00 : ~halts (TM_from_str "1RB---_1RC0RF_0LC0LD_0LE1LD_1RF1RB_1RG0RG_1RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_982_01 : ~halts (TM_from_str "1RB---_1RC0RF_0LC1LD_1LE0LD_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0RC1RD_1RE0RD_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_982_02 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LD_0LE1LD_1RF1RB_1RG0RG_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_982_03 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LD_0LG0RE_1LF0RA_0RG1RE_1RF1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=111 d1a=111 *)
Lemma sbc7_982_04 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LE_1LG1LC_1RA1LD_0RE0RC_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_982_05 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LG_0LE1LD_1RE1RB_1RG0RE_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_982_06 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RA_1LE1LD_1RB0LF_1RC0RG_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_0RD0LA_1RE1RD_1LB0RF_1LC0LG_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_982_07 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RA_1RE1LD_1RF0LB_1LC1RG_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_982_08 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RB_1LE0RE_1RF0LC_0LG0RA_1RD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_09 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RE1LE_0RG0LF_1LC0LE_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_10 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RE1LE_0RG0LF_1LC1RA_1RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_11 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RE1LE_1RG0LF_1LC1RA_1LB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_12 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RE1LE_1RG0LF_1LC1RA_1LB1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_13 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RG1LE_1LB0LF_1LC1LD_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_982_14 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0RC_0RG1LE_1LB0LF_1LC1RA_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
