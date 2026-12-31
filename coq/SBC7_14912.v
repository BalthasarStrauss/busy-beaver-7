(* SBC7_14912.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14912) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_00 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0LA_1RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14912_01 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RB_1LA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_02 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RB_1LA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_03 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RB_1RD0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_04 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RB_1RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_05 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RG_1LA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_06 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LB_0RF0RG_1LA0RD_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_07 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LF_0RF0LA_1RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14912_08 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0LG_0RF0RG_1LA0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14912_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA0RG_0RF0LA_1LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RA_0RF0RG_0LA0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14912_11 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LA_0LA1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14912_12 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LA_0RD0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14912_13 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA0LC_1RA1RG_0RF0LE_1LG0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011000 d1a=- *)
Lemma sbc7_14912_14 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LB_0LF1RA_0RG1LD_0LB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RB_0RF1LA_0LG1RD_0RB0LG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G B C [0] [0] [0;1;0] [0] [0;1;1;1;1;0] [0;1;1;0;0;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
