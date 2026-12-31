(* SBC7_19115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0010 d1a=- *)
Lemma sbc7_19115_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LA0LD_1RE0LB_1RA0LG_0LA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0] [1] [0;0;1;1] [0;0;1;0] [0;0;1;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1LA0LD_1RA1RG_0RB1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LB0LD_1LA0RG_1RA0RG_0RB0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19115_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LB_1RA1RA_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19115_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LB_1RA1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA0RG_0RB1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB1LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19115_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB1LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19115_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LD_1LA0LD_1RA1RG_0RB1LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_19115_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LA0LG_0RA0LF_1RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RA0RG_0LA0RF_1LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_19115_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LA0LG_0RA0RA_1RD1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RA0RG_0LA0LA_1LD1LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_19115_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LB_1LE0LG_1RB1RA_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0RD1RB_1RE0RG_1LB1LA_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19115_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD1LC_1RE1RA_1RF0LB_0LD1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_19115_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LE0LD_0LB0LE_1RF0LG_1RA---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G F A [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
