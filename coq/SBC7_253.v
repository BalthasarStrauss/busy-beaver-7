(* SBC7_253.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 253) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_00 : ~halts (TM_from_str "1RB---_0LC1RC_1LG1LD_0LE1LF_0RF0LB_1LB1RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RG1RD_0RE1RF_0LF0RB_1RB1LE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_01 : ~halts (TM_from_str "1RB---_0LC1RC_1LG1LD_0LE1LG_0RF0LB_1LB1RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RG1RD_0RE1RG_0LF0RB_1RB1LE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_02 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_0RE0LD_1LB1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_03 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_0RE1LB_1LB1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_04 : ~halts (TM_from_str "1RB---_0LC1RC_1RD0LD_0RE1RB_1LB1RF_0RG---_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_253_05 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0RD_0RB1LD_1LF1LE_1RC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1LE0LD_0LB1RD_1RF1RE_1LC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_253_06 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0RD_0RB1RC_1LF1LE_1RC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1LE0LD_0LB1LC_1RF1RE_1LC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_253_07 : ~halts (TM_from_str "1RB---_0LC1RC_1RE0RD_1LE0RB_1RD0RF_1RA1LG_0LF1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_253_08 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_0LC0RE_0RF0LA_1LD1RG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_253_09 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_253_10 : ~halts (TM_from_str "1RB---_0LC1RC_1RE1LD_1LB0LC_1RB1RF_1RG1RD_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_253_11 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1LD_1LA0LE_1LD0LC_1RG1RE_1RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_253_12 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1RD_1LE0RF_1LG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_253_13 : ~halts (TM_from_str "1RB---_0LC1RC_1RF1RD_1LE0RF_1RG0LF_1LE0RC_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_253_14 : ~halts (TM_from_str "1RB---_0LC1RC_1RG1RD_1LE0RG_1LF0LD_1LA1LF_1LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
