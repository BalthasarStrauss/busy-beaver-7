(* SBC7_19121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19121_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_0RD0LE_1RF0LG_1RA---_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1LA0LB_1RA1RA_0RB0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1LA0LG_1RA1RA_0RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19121_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE0LB_1RA1RG_0LA1RE_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19121_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_0RG1RE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_19121_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_1RE1LB_1RC1RA_1RG1RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19121_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD1LB_1RB0LE_0LG0RA_---0LG_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD1RB_1LB0RE_0RG0LA_---0RG_0LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_0RE0LB_1RA0LD_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_0RE0LB_1RA1RA_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19121_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_1LA0LB_1RA1RA_0RB0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_1LA0LB_1RA1RA_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19121_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG0LD_1LE0LB_1RA1RA_0RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19121_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA0LD_0LE1RG_1RD1LC_0RA0LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_19121_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA0LD_1LE1LG_1RA0LB_1RG---_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19121_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RB0LD_1LA0LB_1RA1RG_0RB0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
