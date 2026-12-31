(* SBC7_11988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11988_00 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1LD_0LC1LD_0RA0LG_1LA0RG_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_11988_01 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1LE1RG_0LC0LE_0RD0RA_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1RE1LG_0RC0RE_0LD0LA_1RF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=1 *)
Lemma sbc7_11988_02 : ~halts (TM_from_str "1RB1RF_1LC---_1RF0LD_1LE1RG_0LC0LE_0RD0RA_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LF0RD_1RE1LG_0RC0RE_0LD0LA_1RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=11 *)
Lemma sbc7_11988_03 : ~halts (TM_from_str "1RB1RF_1LC---_1RF1LD_1LE1LF_0LC0LE_0RG0RA_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LF1RD_1RE1RF_0RC0RE_0LG0LA_1RB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=1 *)
Lemma sbc7_11988_04 : ~halts (TM_from_str "1RB1RF_1LC---_1RF1LD_1LE1LF_0LC0LE_0RG0RA_1LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LF1RD_1RE1RF_0RC0RE_0LG0LA_1RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_11988_05 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE0LE_0RA0LC_1LE0RC_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_06 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_0LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_07 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_0LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_08 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_0LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_09 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_10 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11988_11 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1LC_1RA1RF_0RG1RB_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_11988_12 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1LE1RB_0RA0LC_1LE0RC_1RF0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_11988_13 : ~halts (TM_from_str "1RB1RF_1LC---_1RG0LD_1RE1LC_1RA0RE_1RE1RB_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11988_14 : ~halts (TM_from_str "1RB1RF_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
