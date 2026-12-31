(* SBC7_12970.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12970) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_1RE0LD_0LF0RA_1RA1LD_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LC_1RF0LE_1LD1RC_0LE0RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LC_1RF0LE_1LD1RC_1LC0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_12970_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0RD_0RA1RC_1LF0LE_0LD0LB_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_12970_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0LE_1RF1RE_0LG1RA_1RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12970_05 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1LE0RC_1RF0LD_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0RD_0RG1RE_0LF---_0RC0LD_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12970_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LD_1RE1RF_0RA0RD_0RB0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12970_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0LA0LE_1LF0LC_1RB1LD_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_0RA0RE_1RF0RC_1LB1RD_0LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12970_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0LA0LE_1LF0LC_1RB1LD_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0LD_0RA0RE_1RF0RC_1LB1RD_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_1RE0LD_0LF0RA_1RC1LD_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_12970_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB1LG_1RB1RF_1RE0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12970_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1RD_0RC0LD_1LF0RA_0RF0LB_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12970_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12970_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
