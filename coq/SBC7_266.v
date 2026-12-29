(* SBC7_266.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 266) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_266_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1RC_1RE0LB_0RG0LB_0RE1RA_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_266_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1LC0RF_1LA1LE_1RD1RG_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_266_02 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1LC0RF_1LA1LE_1RD1RG_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_266_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_1LC0RG_1LA1LE_1RG1RD_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110010 d1=100010 d1a=- *)
Lemma sbc7_266_04 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_0LB0RB_0LF0LB_0RG0RA_1RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;0;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_266_05 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LB1RE_0RD1LF_0LA0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_1RB1LE_0LD1RF_0RA0RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_266_06 : ~halts (TM_from_str "1RB---_0LC1RF_1LG1LD_1RE0LG_0LF0RD_1LC1RA_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RG1RD_1LE0RG_0RF0LD_1RC1LA_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_07 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RA_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_08 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RA_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_09 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0LE_1LB0RA_0RG0RE_1RD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_266_10 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RB_1LB0RD_0RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_266_11 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RB_1LB0RG_0RD0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_12 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RC_1LB0RA_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_13 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RC_1LB0RA_0RG0RE_0RB0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_266_14 : ~halts (TM_from_str "1RB---_0LC1RF_1RA1LD_0LE0RC_1LB0RA_0RG0RE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.
