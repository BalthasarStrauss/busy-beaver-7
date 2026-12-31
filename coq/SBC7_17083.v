(* SBC7_17083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_17083_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_0LB1LG_1RF0RA_1RB---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17083_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LD_0LF---_0LC0RA_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17083_02 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC0LF_1RA---_0LD0RF_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17083_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC1RF_0LC1RF_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17083_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RA0LD_1LC1RF_0LF---_0LC0RA_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17083_05 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RE0LD_0RB0LA_0LD0RF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17083_06 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RF1LD_0LE0LF_0LC0RA_1RG---_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LG_1LF1RD_0RE0RF_0RC0LA_1LG---_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_17083_07 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RG1LD_1RA1LB_---1RF_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17083_08 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RG0LD_1LE1LC_1RF1RC_---1RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17083_09 : ~halts (TM_from_str "1RB1RE_1LC1LA_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_17083_10 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE0LD_0RA1RC_1RF1LC_0RB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17083_11 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE0LD_0RA1RC_1RF1LC_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17083_12 : ~halts (TM_from_str "1RB1RE_1LC1LD_0LE0LD_0RA1RC_1RG0RF_0LB---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17083_13 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RC---_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LC---_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_17083_14 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LC---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
