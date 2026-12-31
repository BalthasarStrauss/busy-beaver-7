(* SBC7_12199.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12199) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_12199_00 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1RE0LC_1LF0RA_1LD1LF_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1LE0RC_1RF0LA_1RD1RF_1LC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_12199_01 : ~halts (TM_from_str "1RB1RG_0LC---_0LF0RD_1RE0LC_1LF0RA_1LD1LF_1RC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_0RF0LD_1LE0RC_1RF0LA_1RD1RF_1LC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12199_02 : ~halts (TM_from_str "1RB1RG_0LC---_0LF1LD_1LE0LB_0RE1LF_1RA0RC_0RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12199_03 : ~halts (TM_from_str "1RB1RG_0LC---_0RA0LD_1LE1LC_1RF0LD_1LC0RF_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12199_04 : ~halts (TM_from_str "1RB1RG_0LC---_0RA0LD_1LE1LC_1RF0LD_1RG0RF_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12199_05 : ~halts (TM_from_str "1RB1RG_0LC---_0RA0LD_1LE1LC_1RF1RD_1LC0RF_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_12199_06 : ~halts (TM_from_str "1RB1RG_0LC---_0RA0LD_1LE1LC_1RF1RD_1RG0RF_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12199_07 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1LC_0RF0LE_1LF0RG_1RA1RC_1RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_12199_08 : ~halts (TM_from_str "1RB1RG_0LC---_0RD1LD_1RE1LF_1RA0RE_1RD0LA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12199_09 : ~halts (TM_from_str "1RB1RG_0LC---_0RE1LD_1RE0LC_1RF1RF_1RA0LG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12199_10 : ~halts (TM_from_str "1RB1RG_0LC---_0RF1RD_0RE0LG_1LF1RC_0LA0RD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12199_11 : ~halts (TM_from_str "1RB1RG_0LC---_0RG0LD_1RE1LG_0RF0LF_1RA1RC_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12199_12 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0LB_1RE1LE_1LF0RD_0RC0RA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0RB_1LE1RE_1RF0LD_0LC0LA_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12199_13 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0LB_1RE1LE_1LF0RD_0RC0RA_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0RB_1LE1RE_1RF0LD_0LC0LA_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_12199_14 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0LB_1RE1LE_1LF0RD_0RC0RA_1LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC---_1RD0RB_1LE1RE_1RF0LD_0LC0LA_1RG0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.
