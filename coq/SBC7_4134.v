(* SBC7_4134.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4134) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4134_00 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_0RA1LE_0LC0RE_1RG0LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LF_0LA1RE_0RC0LE_1LG0RB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4134_01 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_0RA1LE_0LC0RE_1RG0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LF_0LA1RE_0RC0LE_1LG0RE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_4134_02 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_0RA1LE_0LC1RC_1RG0LE_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LF_0LA1RE_0RC1LC_1LG0RE_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_4134_03 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1LE0LD_0LA1LG_0RE0RA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LF_1RE0RD_0RA1RG_0LE0LA_0LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;1;1;0;0] [1;1;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4134_04 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RE1LD_0LF1RA_0LG0RE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4134_05 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RE1LD_0LG1RA_0LD0RE_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4134_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RE1LD_0LG1RA_1RB0RE_0LD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4134_07 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RE1LD_1LG1RA_0LG0RE_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4134_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LF_0RA0RE_0RG0LC_1LE0LF_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_4134_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LF_0RA0RE_0RG0LC_1LE1LD_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_4134_10 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RB_1RF1LE_0LG0LC_0LC0RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1LB_1LF1RE_0RG0RC_0RC0LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4134_11 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RD_0RF0LE_0LG1LD_1LG0RB_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4134_12 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA1LD_1RG0RA_0RG1LD_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4134_13 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RE_0LA1LD_1RG0RA_0RG1LD_0RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4134_14 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1RF_0LE1RD_1RA1LE_0RB0RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.
