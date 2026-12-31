(* BSIM7_18190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26391579509515 ops=21815073 p=10 *)
Lemma bsim_18190_00 : halts (TM_from_str "1RB1RE_0RC1RF_1LD1RG_0LE0LD_1RA1LD_0RA1RE_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21815089). vm_cast_no_check (eq_refl (Some true)). Qed.
