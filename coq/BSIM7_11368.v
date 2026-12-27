(* BSIM7_11368.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11368) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228902172251949 ops=47045872 p=12 *)
Lemma bsim_11368_00 : halts (TM_from_str "1RB1RF_1LC1LE_0RD1LB_1RA0LE_1LF---_0LC1LG_1LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47045888). vm_cast_no_check (eq_refl (Some true)). Qed.
