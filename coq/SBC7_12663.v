(* SBC7_12663.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12663) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12663_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF0RA_1RG0LG_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_0LF1RE_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12663_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF0LF_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1LF0RA_1RE1RG_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_0LE0RA_1RD0LF_1RG0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RD0LC_1LE0RA_0RF0RA_1RE0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_06 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1LC0LG_0LF0RA_1RA1LG_1RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12663_07 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE0LF_0LD0RA_1RG0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_08 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_1RE1LF_0LD0RA_1RE1LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12663_09 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1RE_0RC1RB_0LG0RA_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12663_10 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1RG_1RF0LG_0LD0RA_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_11 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_1LE0RC_1RF1LG_0LD0RA_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12663_12 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE1RB_1LF0LE_1RG1LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_0RE0LD_1LD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12663_14 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_1RG0LD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
