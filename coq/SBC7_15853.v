(* SBC7_15853.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15853) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_00 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE0LD_0RF1RC_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_01 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE0LD_0RF1RC_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_02 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE0LF_0RF1RC_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_03 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE0LF_0RF1RC_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15853_04 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE0LF_0RF1RC_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_05 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_06 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_07 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_08 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_09 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_10 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_0LE1LE_0RF1RC_0RB0LF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15853_11 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA0RD_1RC0RF_0RF1RD_0RB0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_15853_12 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_0RB---_1LF1LF_0LG0LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LG_1RA1LD_0LB---_1RF1RF_0RG0RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15853_13 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_0RB0LF_0RD1RF_1LA0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15853_14 : ~halts (TM_from_str "1RB1LE_0LC0RG_1LA1RD_1LA0RF_0RF1RD_0RB0LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
