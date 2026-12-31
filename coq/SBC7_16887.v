(* SBC7_16887.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16887) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16887_00 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD---_1RG1LE_0RF0LF_0RA1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_01 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_0RF1LC_0RA---_0LG0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_0RF1LC_0RA---_0LG0RE_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_03 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_0RF1LC_0RA---_0LG1RF_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_04 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_0RF1LC_0RA---_1LG0RE_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_05 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RE1LC_0RA1LF_---0RG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_06 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RE1LC_0RA1LF_0LG0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_07 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RF1LC_0RA---_0RA0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_08 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RF1LC_0RA---_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16887_09 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RF1LC_0RA0LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_10 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RF1LC_0RA0RG_0RA1LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16887_11 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LE_1RF1LC_0RA1LG_0RA0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_12 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD0LG_0RE1RE_0LF0RG_1RG1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16887_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_0LD1LE_1RG1LC_0RE0LF_0RA---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16887_14 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LA---_0RG1LE_1RF1RB_0RA1LB_0LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
