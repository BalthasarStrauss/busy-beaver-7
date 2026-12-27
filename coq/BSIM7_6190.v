(* BSIM7_6190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104355767142340 ops=35599531 p=4 *)
Lemma bsim_6190_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RD1LD_1RA0LC_1RF1LC_1RD0LE_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35599547). vm_cast_no_check (eq_refl (Some true)). Qed.
