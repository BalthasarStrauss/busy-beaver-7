(* SBC7_18384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18384_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RB_1RF1RG_1RB0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RB_1RF1RG_1RB0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LB_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LB_1RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LC_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18384_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LC_1RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18384_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LC_1RB0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18384_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LG_1RB0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18384_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LC_0RB1RG_1RF0LG_1RB0RD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18384_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LB_1RF0RG_0RA0RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18384_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LB_1RF1RG_0RA0LE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18384_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LB_1RF1RG_0RA0RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18384_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LG_1RF1RD_0RA0LE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18384_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0RB0LG_1RF1RD_0RA0RB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;0;1] [1] [0;1;0] 15000%N. Qed.
