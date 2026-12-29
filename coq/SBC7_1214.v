(* SBC7_1214.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1214) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1214_00 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_1RF1LB_0RA0RG_0RG1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_1LF1RB_0LA0LG_0LG1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1214_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1LD_1LE---_1RF1LB_0RA0RG_1RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RE1RD_1RE---_1LF1RB_0LA0LG_1LE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_1214_02 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LE1RD_1LE0RA_1RF1LB_---1RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1214_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_1RE---_1LA0RB_1LE1LB_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_1LE---_1RA0LB_1RE1RB_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1214_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_1RE---_1LA0RB_1LE1LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_1LE---_1RA0LB_1RE1RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1214_05 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_1RE---_1LA1LF_1LE1LB_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_1LE---_1RA1RF_1RE1RB_0LA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_1214_06 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_1RE---_1LA1LF_1LE1LB_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_1LE---_1RA1RF_1RE1RB_0LA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1214_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1RD_1LE0RF_1RF0LD_0RA0RA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_1214_08 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LG1LD_1RC0RE_1RA1RF_0RD---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1RG1RD_1LC0LE_1LA1LF_0LD---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1214_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0RE0LD_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1214_10 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0RE1LB_1LB1RF_0RB0LA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1214_11 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_0RF0RD_0LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1214_12 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_0RF0RD_0LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1214_13 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_0RF0RD_1LA---_0RB1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1214_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD1LC_1LA1RE_0RF0RD_1LA---_0RB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
