(* SBC7_17208.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17208) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17208_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1RC_1RB0LC_1RA1RG_---0RE_0LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_17208_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_0LE1LA_1RF1LC_0RA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17208_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LE1RD_0RA0RF_1RB0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17208_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LE1RD_0RA0RG_1RB---_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_17208_04 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RA0LD_1LE1RD_0RA0RG_1RB---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17208_05 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RB0LD_1LC1RB_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17208_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RB0LD_1LC1RD_1RF---_0RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_07 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_0RG0LE_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_08 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_0RG0LE_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_0RG0LE_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_---1RA_1LC0RA_0RG0LE_1LG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_11 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_0RG1RA_1LC0RA_0RC0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_12 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_0RG1RA_1LC0RA_0RC0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_13 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_1RG1RA_1LC0RA_0RC0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17208_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RD0LB_1RG1RA_1LC0RA_0RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
