(* SBC7_12724.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12724) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12724_00 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE0LB_0LC0RA_1RE1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12724_01 : ~halts (TM_from_str "1RB---_1LC0RD_1RB0LD_0RE0LB_0LF0RA_1LG0RB_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12724_02 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LG_1LF1RA_1RG1RE_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12724_03 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0RD_0RE0LE_1LB1RG_---0RE_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12724_04 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_1LA0RC_1LG0RD_0RD1LE_0LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RF1RD_1RA0LC_1RG0LD_0LD1RE_0RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12724_05 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0RD_1LA0RD_0LF0LA_0RB0LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0RG0LD_1RA0LD_0RF0RA_0LB0RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_12724_06 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RB0LF_0LC1RF_1LG0RD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_0LA1RD_1LB0RF_0RC1LF_1RG0LD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12724_07 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LE1LG_1RB1LF_1RB0LD_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RA1RD_1RE1RG_1LB1RF_1LB0RD_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12724_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1RA1RE_0RF1LC_1RD1RG_0RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F B F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12724_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LF1RD_0RE1LE_0RG0LC_1RG1RD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12724_10 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_0RB1LE_1RG0LF_1RA0LF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_12724_11 : ~halts (TM_from_str "1RB---_1LC0RE_1RB0LD_0RB1LE_1RG0LF_1RC0LF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12724_12 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LC1LF_0LF1RA_0RC1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12724_13 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_1LC1LF_0LF1RA_0RC1RG_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12724_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0RE0LC_0RG0LB_0LF0RA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
