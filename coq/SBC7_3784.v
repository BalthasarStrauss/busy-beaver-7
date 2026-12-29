(* SBC7_3784.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3784) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_00 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0LG_1RF0LF_1LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0RG_1LF0RF_1RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_01 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0LG_1RG1LC_1LD---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0RG_1LG1RC_1RD---_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_02 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE0RB_1LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE0LB_1RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_03 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RA1RD_1LE1LE_1LA0LE_1LG---_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LA1LD_1RE1RE_1RA0RE_1RG---_1RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_04 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RE1RD_1LE0LG_1RB0LF_1LD0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LE1LD_1RE0RG_1LB0RF_1RD0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3784_05 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RE1RD_1LE0LG_1RB0LF_1LD0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_0LE1LD_1RE0RG_1LB0RF_1RD0LB_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3784_06 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RF1LD_0LE0LG_1LB---_0RG1RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3784_07 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RF1LD_0LE1LB_1LB---_0RG1RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3784_08 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RF1LD_0LE1LF_1LB---_0RG1RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_3784_09 : ~halts (TM_from_str "1RB0LF_0LC0RB_0RF1LD_0LE1RA_1LB---_0RG1RG_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3784_10 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD0RD_1RE0LG_1LA1RB_0RB---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD0LD_1LE0RG_1RA1LB_0LB---_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3784_11 : ~halts (TM_from_str "1RB0LF_0LC0RB_1LD0RD_1RE0LG_1LA1RB_0RB---_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1RD0LD_1LE0RG_1RA1LB_0LB---_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3784_12 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3784_13 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_3784_14 : ~halts (TM_from_str "1RB0LF_0LC0RB_1RE1LD_1LE0LF_0RA1LF_0LC0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LB_1LE1RD_1RE0RF_0LA1RF_0RC0RG_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
