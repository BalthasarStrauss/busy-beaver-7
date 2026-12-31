(* SBC7_14767.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14767) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14767_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_0RB0RF_1LA0LB_0LB---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14767_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_0RB0RF_1LA0LB_0LB---_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14767_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_0RB1RF_1LA0LB_1LB---_1RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14767_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_1LC0RC_0RF0LF_1RA0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_14767_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_1LC0RC_0RF0LF_1RA0LB_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C G [0] [0] [0;0;1] [0] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=101110 d1=101111 d1a=- *)
Lemma sbc7_14767_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LE1RA_1RC1RB_1RD0LF_1LD0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D B [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14767_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0RE_0LB---_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14767_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LF0RD_0RB0RE_0LB---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14767_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LG1LD_1RE1LA_---1RF_0RB1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14767_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE---_1LF0RG_0LC0LB_0RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA0RD_0RE---_1RF0LG_0RC0RB_0LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_14767_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA0LD_0LE0RA_1LF---_1RG0LC_1LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14767_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD1RA_0RB0LE_1LF0RD_1RB1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14767_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RD1RA_0RB0LE_1LF1LC_1RB1LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14767_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1LD_1RC1LE_1LF---_1RB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1RD_1LC1RE_1RF---_1LB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14767_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0LG0LE_1LB0LF_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0RG0RE_1RB0RF_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
