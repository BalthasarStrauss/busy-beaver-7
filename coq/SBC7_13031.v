(* SBC7_13031.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13031) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1RF1RE_0RB0LE_0RE0RD_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13031_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RC_1LF0RD_1LG1LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0RE0LC_1RF0LD_1RG1RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13031_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB0LD_0LF1RG_0RA0LC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB0RD_0RF1LG_0LA0RC_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13031_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB0LG_0LF0RG_0RA0LC_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB0RG_0RF0LG_0LA0RC_1LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13031_04 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RA0LD_1LE1RF_1RF0LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RB1RD_1RA1LE_1RF0LE_0LD0RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_13031_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RC0LD_1LE1LC_1RF1RE_0LG0LE_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13031_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LB_0LC1RE_1RF1RG_0RC0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13031_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_1LE0RG_1RB0RF_0RD0LB_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1RE0LC_0LF0RA_1RA1LD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13031_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LD_0LB0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_1LD0LB_0LB0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13031_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_1LD0LB_0LD0RA_0RF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
