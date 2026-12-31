(* SBC7_20104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20104_00 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LE0RD_1LC1RA_1LE0LF_1LA1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20104_01 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LE1RD_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20104_02 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LE1RD_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20104_03 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LF1RD_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20104_04 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LF1RD_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_20104_05 : ~halts (TM_from_str "1RB1RC_1LA0RG_0LG1LD_0RE0LE_1RD0LF_1LC---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_0RG1RD_0LE0RE_1LD0RF_1RC---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20104_06 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LD1RC_1LF1LE_0LB0LD_0LG0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1RD1LC_1RF1RE_0RB0RD_0RG0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20104_07 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LD1RC_1LF1LE_0LB0LD_1RB0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA0LG_1RD1LC_1RF1RE_0RB0RD_1LB0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_20104_08 : ~halts (TM_from_str "1RB1RC_1LA0RG_1LF0LD_1LE1RE_1RF0LC_0RC0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20104_09 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RD0LD_0RA1LE_0LC0RF_1LD0RD_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20104_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_1LG1LE_1LC---_0RA0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20104_11 : ~halts (TM_from_str "1RB1RC_1LA1LD_---0LB_1LE0LC_1RF0RB_1RB1RG_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_20104_12 : ~halts (TM_from_str "1RB1RC_1LA1LD_0LC1RD_1LE0RA_1LF0LE_1LB1LG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RA1RD_0RC1LD_1RE0LA_1RF0RE_1RB1RG_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D E G [1] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20104_13 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RE0LD_0RA1LE_0LF0RG_1RD0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20104_14 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RE0LD_0RA1LE_0LF0RG_1RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
