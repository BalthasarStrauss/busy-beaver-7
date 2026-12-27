(* BSIM7_6214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=238654450044535 ops=37781382 p=8 *)
Lemma bsim_6214_00 : halts (TM_from_str "1RB1RG_1LC0LE_---1RD_1RA1LB_1LF1RE_1LD1LD_1RF0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37781398). vm_cast_no_check (eq_refl (Some true)). Qed.
