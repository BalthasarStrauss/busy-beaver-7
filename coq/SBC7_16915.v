(* SBC7_16915.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16915) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16915_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1LE0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1LE1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1LE1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_1RF0RA_1RA0LG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_1RF0RA_1RA1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16915_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_1RF0RF_1RD1RE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
