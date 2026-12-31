(* SBC7_11726.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11726) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11726_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11726_01 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11726_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LC0RF_1RG1RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11726_03 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LG0RF_0RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_11726_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LB_1LG0RF_1RG1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_0LC0RB_0LG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11726_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_0LC0RB_0LG1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=110 d1a=11 *)
Lemma sbc7_11726_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_0LC0RB_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;0] [1;1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_0LC0RB_1RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_1LC0RB_0LG1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11726_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_1LC0RB_0LG1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_1LC0RB_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_1LC0RB_1RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_11726_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1LF_1LC0RB_1RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11726_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LD0LB_1RA1RF_0LC0RB_0LG1LF_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
