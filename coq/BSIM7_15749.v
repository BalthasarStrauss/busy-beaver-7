(* BSIM7_15749.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5201485132783 ops=27380693 p=12 *)
Lemma bsim_15749_00 : halts (TM_from_str "1RB1LA_0RC0RF_1LD0RG_0LE0RA_1LF0LE_1RD0LD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27380709). vm_cast_no_check (eq_refl (Some true)). Qed.
